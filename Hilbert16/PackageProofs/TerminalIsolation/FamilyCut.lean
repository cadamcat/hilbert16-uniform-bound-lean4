import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorForwardReady
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.PreparedData
import Hilbert16.PackageProofs.TerminalIsolation.RealValues
/-!
# Terminal records for selected families

A common offset puts the original family in its working window. The
successor retains the lift and takes its terminal collar past the chosen
edge. Source: 03-separation.tex:91–112,1104–1136,1335–1374.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalIsolation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

/-- The chosen terminal narrowing retains all numerical geometry and good
contours and starts at the selected left edge.
Source: 03-separation.tex:91–112,1118–1136. -/
def terminalCut {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (last : p.val + 1 = m) (left : ℝ) : AngularNarrowing geometry p :=
  terminalTailNarrowing (terminalNarrowing geometry p last)
    (max geometry.commonStart left) (le_max_left _ _)

/-- The old packet is read through the selected family's actual values.
Its working threshold and the retained lift give one common offset
for all successor comparisons. Source: 03-separation.tex:91–112,1104–1136,1335–1374. -/
theorem exists_old_real_offset {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    {G : CoupledFamily S.family S.evaluation p ell} (P : SelectedCoupledFamily D.pathSupply G) :
    ∃ offset : ℝ, 0 ≤ offset ∧ ∀ q (next : SelectedCoupledPrefix D.pathSupply p ell),
      SamePacketPath (S.family.test q) next.test →
      (next.evaluation ()).lift = (S.evaluation q).lift →
      ∀ sign (u : ℝ), (S.family.test q).workingAnchor + offset ≤ u →
        (u : ℂ) ∈ coupledDomain next.test.geometry sign p →
        next.test.InWindow next.coupled.bounds.threshold u →
        (next.coupled.packet () sign).value u = ((P.selected q).coupled.packet () sign).value u := by
  obtain ⟨offset, ho, hr⟩ :=
    Hilbert16.PackageProofs.FirstLeafTargetFamilies.leaf_anchor_forward_ready S
      G.bounds.threshold G.bounds.threshold_expressions
  refine ⟨offset, ho, ?_⟩
  intro q next same lifts sign u hu hnext hw
  have ha : (S.family.test q).workingAnchor - R.backstep ≤ u :=
    (sub_le_self _ R.backstep_nonnegative).trans ((le_add_of_nonneg_right ho).trans hu)
  have hs : (S.family.test q).geometry.commonStart < u :=
    (S.family.test q).geometry_backstep.trans_lt
      ((sub_lt_self _ R.backstep_positive).trans_le ((le_add_of_nonneg_right ho).trans hu))
  rw [P.values]
  exact coupled_real_value_eq_from_family G q next same lifts sign u
    (real_mem_coupled_domain _ sign p u hs) hnext ⟨ha, hr q u hu⟩ hw

end Hilbert16.PackageProofs.TerminalIsolation
