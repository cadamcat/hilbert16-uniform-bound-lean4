import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.FormulaCommonRoom
import Hilbert16.CleanRoom.Tools.RegimeIndependentAdmissibility
/-! # Storing a literal formula on a fresh common-room chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag Tag' : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {Z : Fin (d+1) → RealPacketField Tag' G N c}
  {B : PacketRegimeWitness (Y 0).core} {B' : PacketRegimeWitness (Z 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual new formula calculation is storable when the old
positive formula is evaluated on the common admitted ordinary room
at the same selected physical reference points. The resulting
storage is a genuine operation on the new chart. -/
theorem store_on_common_room (H : StageHistory source Y B) (H' : StageHistory source Z B')
    (calculus : Packages.FormulaPacketClosure source)
    (W : PacketRegimeWitness (Y 0).core) {s : ℕ → ℕ} (hs : StrictMono s) (points : B'.point = W.point ∘ s)
    (common : ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in atTop, ∀ t ∈ Metric.ball c r,
      ∀ᶠ x in 𝓝 (Fin.append t (fun j => B'.point q (Fin.natAdd N j))),
        (∀ i, (Y i).value x = (Z i).value x) ∧ (Y 0).scale x = (Z 0).scale x)
    (f : PacketFormula (d+1) N M K) (adm : Stage.wellFormed Y B f)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive) :
    ∃ (adm' : Stage.wellFormed Z B' f) (ok' : (H'.packet f).isSome)
      (pos' : ((H'.packet f).get ok').Positive) (can' : Stage.canStore Z B' f ok'),
      Nonempty (OrdinaryPacketLimit ((H'.packet f).get ok')) := by
  have oldAdm := H.admissible_reanchor calculus W f adm
  have adm' : Stage.wellFormed Z B' f :=
    PacketFormula.admissible_of_common_room hs points B'.ordinary_converges common f oldAdm
  obtain ⟨oldOk,result,pay⟩ := (calculus.1 H.endpoint).1 f adm
  have posOld : ((H.packet f).get oldOk).Positive := pos
  have bound : PacketFormula.BoundedNear W.point c (H.value f) :=
    (result.reanchor W).boundedNear_of_positive posOld
  have bound' : PacketFormula.BoundedNear B'.point c (H'.value f) :=
    PacketFormula.BoundedNear.on_common_room hs points common f bound
  obtain ⟨ok',result',pay'⟩ := (calculus.1 H'.endpoint).1 f adm'
  have pos' := result'.2.2.2 bound'
  obtain ⟨can',limit⟩ := pay' pos'
  exact ⟨adm',ok',pos',can',limit⟩

#print axioms store_on_common_room

end Hilbert16.CleanRoom.StageHistory
