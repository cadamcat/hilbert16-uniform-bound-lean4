import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Transport
/-! # Retained flag placement at physical references

An ordinary correction or selection preserves the original flag
placement. A retained comparison of two calculated stages thus
has the same independent input and scale placements when those
actual stages are reanchored. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:383–401,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The embedding of the original flag is unchanged at each
actual position of a calculation. -/
theorem StageChain.path_oldNode {M K : ℕ} {G : FlagSignature M K} {free : Fin k ↪o Fin K}
    {Tag : Type} {N d : ℕ} {c : Space N} {Y : Fin (d+1) → RealPacketField Tag G N c}
    {B : PacketRegimeWitness (Y 0).core} (H : StageChain source free Y B) :
    ∀ q ∈ H.path, HEq q.before.oldNode H.oldNode := by
  induction H with
  | start O _ => intro q hq; simp [StageChain.path] at hq
  | absorb H _ _ _ _ _ _ ih | move H _ _ _ ih | adjust H _ _ _ _ ih | narrow H _ _ _ _ ih
  | implicit H _ _ _ _ _ _ _ ih | subsequence H _ _ ih =>
    intro q hq
    rcases List.mem_append.mp hq with prior | last
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp prior
      exact ih p hp
    · obtain rfl := List.mem_singleton.mp last
      rfl

/-- An earlier position has the same original flag embedding. -/
theorem Endpoint.Earlier.oldNode {U V : Endpoint source} (h : U.Earlier V) : HEq U.oldNode V.oldNode := by
  rcases h with rfl | ⟨p,hp,rfl⟩
  · rfl
  · exact V.history.chain.path_oldNode p hp

/-- Transport the algebraic retained comparison to actual
reanchored stages with literally the same calculated fields. -/
theorem Retention.on_calculated_fields {U V G J : Endpoint source} (p : Retention U V)
    (old : U.SameCalculatedFields G) (new : V.SameCalculatedFields J)
    (oldHistory : U.Earlier G) (newHistory : V.Earlier J) :
    ∃ q : Retention G J, HEq q.node p.node ∧ HEq q.free p.free ∧ HEq q.ordinary p.ordinary ∧
      HEq q.slot p.slot ∧ (p.Passive → q.Passive) := by
  rcases U with ⟨TU, MU, KU, NU, dU, FU, bU, YU, AU, HU⟩
  rcases V with ⟨TV, MV, KV, NV, dV, FV, bV, YV, AV, HV⟩
  have nodeOld := oldHistory.oldNode
  have nodeNew := newHistory.oldNode
  obtain ⟨kOld,freeOld⟩ := oldHistory.oldFree
  obtain ⟨kNew,freeNew⟩ := newHistory.oldFree
  obtain ⟨AG,HG,rfl⟩ := old
  obtain ⟨AJ,HJ,rfl⟩ := new
  have nOld := eq_of_heq nodeOld
  have nNew := eq_of_heq nodeNew
  let q : Retention HG.endpoint HJ.endpoint :=
    { node := p.node
      free := p.free
      ordinary := p.ordinary
      slot := p.slot
      zero := p.zero
      base := p.base
      original := fun i => by rw [← nOld,← nNew]; exact p.original i
      oldFree := fun i => by
        have oldEq := freeOld i
        have newEq := freeNew i
        change Fin.cast kOld (HU.endpoint.oldFree i) = HG.endpoint.oldFree i at oldEq
        change Fin.cast kNew (HV.endpoint.oldFree i) = HJ.endpoint.oldFree i at newEq
        have oldCast : Fin.cast kOld (HU.endpoint.oldFree i) = HU.endpoint.oldFree i := Fin.ext rfl
        have newCast : Fin.cast kNew (HV.endpoint.oldFree i) = HV.endpoint.oldFree i := Fin.ext rfl
        rw [← oldEq,← newEq,oldCast,newCast]
        exact p.oldFree i
      freeNode := p.freeNode
      dependent := p.dependent
      coefficients := p.coefficients
      unused := p.unused }
  exact ⟨q,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,fun hp => hp⟩

#print axioms StageChain.path_oldNode
#print axioms Endpoint.Earlier.oldNode
#print axioms Retention.on_calculated_fields

end Hilbert16.CleanRoom
