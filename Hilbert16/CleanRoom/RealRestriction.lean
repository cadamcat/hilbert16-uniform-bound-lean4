import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreComputed
import Hilbert16.CleanRoom.Tools.JointLawStoreCut
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Restriction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.Pending.RestrictedSourceRetention
import Hilbert16.OrdinaryPacketPackages.Restriction.Bounds
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Data
/-! # Restriction to an actual smaller product of independent inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open Hilbert16.OrdinaryPacketPackages Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core}

/-- The restriction carries the old construction on the actual
restricted requests. The growth estimate uses exactly the old
history, with the same label and growth bound.
Source: `04-calculus.tex:34–77,95–122,223–241`. -/
theorem law_on_product {C : PacketCore Tag G N c} (D : ProductRoom C)
    (law : ComplexDatumLaw C) (points : PacketRegimeWitness D.core) :
    ComplexDatumLaw D.core := by
  obtain ⟨datum, ⟨supply⟩, cuts, rebase, growth⟩ := law
  obtain ⟨stored,domains⟩ := D.restrictedData_sourceRetention datum points cuts rebase
  refine ⟨D.restrictedData datum points, restriction_complexSupply D datum points supply,
    stored, domains, ?_⟩
  intro history label refined
  exact D.toLabelGrowth (growth history label refined)

/-- Both coordinate projections land in the old domains because
the retained product is nonempty. The old flag, logarithms and
complex inputs are unchanged. Source: `05-elimination.tex:35–48,
691–705`. -/
theorem recut_law {C : PacketCore Tag G N c} (law : ComplexDatumLaw C)
    (W : PacketRegimeWitness C) {O : Set (Space N)} {V : Set (Space K)}
    (inside : Inside C O V) (points : ∀ a, W.point a ∈ productSet O V) :
    ComplexDatumLaw (recut C O V inside) := by
  have covers (y : Space N) (v : Space K) (hy : y ∈ O) (hv : v ∈ V) :
      y ∈ C.ordinaryDomain ∧ v ∈ C.freeDomain := by
    have mem : Fin.append y v ∈ productSet O V := by simp [productSet,hy,hv]
    simpa only [Fin.append_left, Fin.append_right] using
      (C.real_domain_product _).mp (inside.2.2.2 mem)
  let D : ProductRoom C :=
    ⟨O,inside.1,inside.2.1,fun y hy => (covers y _ hy (points 0).2).1,
      V,inside.2.2.1,fun v hv => (covers c v inside.2.1 hv).2⟩
  obtain ⟨W'⟩ := D.exists_regime W (Eventually.of_forall fun a => (points a).2)
  exact law_on_product D law W'

/-- The restriction part of the calculus holds for every
computed stage, simultaneously for its whole operand list. -/
theorem StageHistory.restrictions (H : StageHistory source Y B) : H.Restrictions :=
  H.ready.raw.cuttable B

/-- The complete formation conclusion now follows as soon as the
indexed formula evaluates. All later fields and the room of the
newly stored slot are computed by this history.
Source: `04-calculus.tex:185–241,561–586,623–652`. -/
theorem StageHistory.formed_of_success (H : StageHistory source Y B)
    (f : PacketFormula (d + 1) N M K) (ok : (H.packet f).isSome) : H.Formed f :=
  H.formed_of_computed (fun E => E.history.restrictions) f ok

#print axioms law_on_product
#print axioms recut_law
#print axioms StageHistory.restrictions
#print axioms StageHistory.formed_of_success

end Hilbert16.CleanRoom
