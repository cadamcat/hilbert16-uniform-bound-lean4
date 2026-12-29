import Hilbert16.RootTargets.RootFamily
import Hilbert16.PackageProofs.TerminalIsolation.StateFacts
import Hilbert16.PackageProofs.TerminalIsolation.UniformPieceSourceData
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.BandComparisons
import Hilbert16.PackageProofs.TerminalIsolation.OldJoinErrors
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.CollarDefects
import Hilbert16.PackageProofs.TerminalIsolation.CoupledPacket
import Hilbert16.PackageProofs.TerminalIsolation.RaisedBounds
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Domains
import Hilbert16.PackageProofs.TerminalIsolation.CoupledOpenDomain
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.CutoffEnvelope
/-!
# The actual terminal construction

A single later request supplies the terminal collar, normalization,
source correction and bounded domain. The same history, path and lifts
are retained through the construction, and each normalized source is the
global product with the holomorphic last-coordinate multiplier.
Source: 03-separation.tex:104–112,174–205,435–481,1065–1147,1226–1238.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m}

/-- The inner terminal domain cut by the top of the last collar.
Source: 03-separation.tex:1118–1147. -/
def preparedTerminalDomain {P : FreePath F} (geometry : AngularGeometry P)
    (sign : Bool) (p : Fin m) : Set ℂ :=
  coupledDomain geometry sign p ∩
    {z | signedHeight sign z < (geometry.room sign p).good z.re +
      (geometry.room sign p).collarWidth z.re}

/-- The selected terminal narrowing may start farther along the same path.
Only the left edge changes. Source: 03-separation.tex:91–112,1118–1136. -/
def terminalTailNarrowing {P : FreePath F} {geometry : AngularGeometry P}
    (N : AngularNarrowing geometry p) (left : ℝ) (hl : N.geometry.commonStart ≤ left) :
    AngularNarrowing geometry p where
  geometry := (Hilbert16.Separation.tailAngularNarrowing N.geometry p left hl).geometry
  domains := fun sign j =>
    ((Hilbert16.Separation.tailAngularNarrowing N.geometry p left hl).domains sign j).trans
      (N.domains sign j)
  logarithms := N.logarithms
  backgrounds := N.backgrounds
  weight := N.weight
  power := N.power
  inner_epsilon := N.inner_epsilon
  inner_joins := fun sign j u hj hu ho => N.inner_joins sign j u hj
    (by rw [N.geometry.common_start]; exact hl.trans_lt hu) ho
  inner_rooms := fun sign j u hj hu ho => N.inner_rooms sign j u hj
    (by rw [N.geometry.common_start]; exact hl.trans_lt hu) ho
  coupled_subset := fun sign =>
    ((Hilbert16.Separation.tailAngularNarrowing N.geometry p left hl).coupled_subset sign).trans
      (N.coupled_subset sign)

/-- The cut preserves the terminal contour and the entire domain to its right.
Source: 03-separation.tex:91–112,1118–1136. -/
theorem terminalTail_domain {P : FreePath F} {geometry : AngularGeometry P}
    (N : AngularNarrowing geometry p) (left : ℝ) (hl : N.geometry.commonStart ≤ left)
    (sign : Bool) :
    preparedTerminalDomain (terminalTailNarrowing N left hl).geometry sign p =
      preparedTerminalDomain N.geometry sign p ∩ {z | left < z.re} := by
  ext z
  have heq : coupledDomain (terminalTailNarrowing N left hl).geometry sign p =
      coupledDomain N.geometry sign p ∩ {z | left < z.re} :=
    Hilbert16.Separation.tailAngularGeometry_coupledDomain N.geometry p left hl sign
  constructor
  · exact fun hz => ⟨⟨(heq.subset hz.1).1, hz.2⟩, (heq.subset hz.1).2⟩
  · exact fun hz => ⟨heq.superset ⟨hz.1.1, hz.2⟩, hz.1.2⟩

/-- Every point of the cut collar lies in the original collar past the chosen edge.
Source: 03-separation.tex:91–112,1065–1136. -/
theorem terminalTail_collar {P : FreePath F} {geometry : AngularGeometry P}
    (N : AngularNarrowing geometry p) (left : ℝ) (hl : N.geometry.commonStart ≤ left)
    (sign : Bool) {z : ℂ}
    (hz : z ∈ ((terminalTailNarrowing N left hl).geometry.room sign p).collar) :
    z ∈ (N.geometry.room sign p).collar ∧ left < z.re :=
  ⟨⟨(Hilbert16.Separation.tailAngularNarrowing N.geometry p left hl).domains sign p hz.1, hz.2⟩,
    hz.1.1⟩

end Hilbert16.PackageProofs.TerminalIsolation
