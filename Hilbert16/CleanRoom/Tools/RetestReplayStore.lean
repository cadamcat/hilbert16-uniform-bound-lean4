import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestAncestorClock
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.RetestStoredSeries
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.RetestAlongHistory
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The common clock through a positive stored formula -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source}


/-- The signed terminal series of a successful raised expression
are the pullbacks of the old series, with zero at inserted exponents. -/
def RetainedFormulaSeries (source : RootCertificate P A) : Prop :=
  ∀ (E D : Endpoint source) (p : Retention E D) (sub : ℕ → ℕ), p.chronological sub →
    ∀ (f : PacketFormula (E.d+1) E.n E.m E.k)
      (old : (E.history.packet f).isSome) (new : (D.history.packet (p.raise f)).isSome),
      ∀ sign, (((D.history.packet (p.raise f)).get new).core.tree.array sign).toHahnSeries =
        p.reindexSeries (((E.history.packet f).get old).core.tree.array sign).toHahnSeries

/-- The mandatory store restriction merely takes a later tail of the
same synchronized sequence. It requires no additional selection instruction. -/
theorem replayAlong_store (calculus : Packages.FormulaPacketClosure source)
    (series : RetainedFormulaSeries source) (replay : ReplayAlongHistory E)
    (f : PacketFormula (E.d+1) E.n E.m E.k) (adm : Stage.wellFormed E.slots E.anchors f)
    (old : (E.history.packet f).isSome) (pos : ((E.history.packet f).get old).Positive)
    (can : Stage.canStore E.slots E.anchors f old) :
    ReplayAlongHistory ((E.history.absorb f adm old pos can).endpoint) := by
  intro J g s u v prim hu hv tick corrected
  let E' := (E.history.absorb f adm old pos can).endpoint
  have h : E.Earlier E' := (E.history.storeSegment f adm old pos can).earlier
  have clock : E.indexAt E' h = fun a => a + (Stage.store_tail E.slots E.anchors f old E.history.ready can).choose := by
    funext a
    apply E.history.strict.injective
    exact congrFun (Endpoint.ancestor_clock h).2 a
  obtain ⟨Tag,M,K,N,d,G,c,Y,B,H,first,p,w,hw,ins,chron,hit,keep,cuts,kept⟩ :=
    replay.prefix h g s u v prim hu hv tick corrected
  let D := H.endpoint
  obtain ⟨new,_,_⟩ := (calculus.1 D).1 _ (chron.1.admissible f adm)
  have formal := series E D p _ chron f old new
  have built := chron.1.retested_positive f old pos new
  let onset (a : ℕ) := a + (Stage.store_tail D.slots D.anchors (p.raise f) new D.history.ready built.2.1).choose
  have onsetStrict : StrictMono onset := fun _ _ hab => Nat.add_lt_add_right hab _
  let D' := (D.history.absorb (p.raise f) (chron.1.admissible f adm) new built.1 built.2.1).endpoint
  let out : Retention E' D' := ⟨p.node,p.free,p.ordinary,Retention.appendSlots p.slot,p.appendSlots_zero,p.base,p.original,p.oldFree,p.freeNode,p.dependent,p.coefficients,p.unused⟩
  have now : out.chronological (v ∘ w ∘ onset) := p.storeBoth_chronological f adm old pos can new chron formal
    ((hv.comp hw).comp onsetStrict) (Eventually.of_forall fun a => congrFun clock (v (w (onset a))))
  have hD : D.Earlier D' := (D.history.storeSegment (p.raise f) (chron.1.admissible f adm) new
    (chron.1.retested_positive f old pos new).1 (chron.1.retested_positive f old pos new).2.1).earlier
  refine D'.reached _ ⟨hD.first_eq.symm.trans first,out,w ∘ onset,hw.comp onsetStrict,
    ⟨ins.1,ins.2.1,ins.2.2.1,ins.2.2.2⟩,now,?_,?_,?_,
    kept.snoc_other hD (D.history.absorb_instructions _ _ _ _ _) (fun h => by cases h) rfl rfl⟩
  · intro a
    change p.project (D.anchors.point (onset a)) = E.anchors.point (v (w (onset a)) + (Stage.store_tail E.slots E.anchors f old E.history.ready can).choose)
    simpa only [clock,Function.comp_apply] using hit (onset a)
  · intro a
    exact keep (onset a)
  · change H.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E'.field.core.freeDomain)
    refine H.chain.cutsAdmit_mono cuts (fun x hx => ?_)
    let y : Space (E.n+E.k) := Fin.append E.b (x ∘ p.free)
    have here : y ∈ E'.field.core.realDomain := (E'.field.core.real_domain_product y).mpr
      ⟨by change (fun j => y (Fin.castAdd E.k j)) ∈ E'.field.core.ordinaryDomain; rw [show (fun j => y (Fin.castAdd E.k j)) = E.b from funext fun _ => Fin.append_left _ _ _]; exact E'.field.core.ordinary_contains,
        by change (fun j => y (Fin.natAdd E.n j)) ∈ E'.field.core.freeDomain; rw [show (fun j => y (Fin.natAdd E.n j)) = x ∘ p.free from funext fun _ => Fin.append_right _ _ _]; exact hx⟩
    have oldRoom := (Stage.store_restriction E.slots E.anchors f old E.history.ready can).real_subset here
    have read := (E.field.core.real_domain_product y).mp oldRoom |>.2
    rwa [show (fun j => y (Fin.natAdd E.n j)) = x ∘ p.free from funext fun _ => Fin.append_right _ _ _] at read

#print axioms replayAlong_store

end Hilbert16.CleanRoom
