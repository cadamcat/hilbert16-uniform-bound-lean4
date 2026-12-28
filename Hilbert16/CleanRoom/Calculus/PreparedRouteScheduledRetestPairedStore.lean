import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetainedFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetainedStore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAppend
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestStore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZeroLimits
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Chronology of the two literal stores in an exact retest -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source}
  (p : ScheduledPreparedRetention E D) (f : PacketFormula (E.d+1) E.n E.m E.k)
  (valid : Stage.wellFormed E.slots E.anchors f)
  (old : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots f))
  (oldPos : (old.next.fields old.slot).Positive)
  (valid' : Stage.wellFormed D.slots D.anchors (p.raise f))
  (new : ScheduledPreparedState.Reading D.slots D.anchors (value D.slots (p.raise f)))
  (newPos : (new.next.fields new.slot).Positive)

/-- The two stored results occupy the two appended slots, while every
previous field keeps the same retained position on its recut.
Source: `04-calculus.tex:197–241,1121–1133`. -/
def afterPairedStores : ScheduledPreparedRetention (E.chain.absorb f valid old oldPos).endpoint
    (D.chain.absorb (p.raise f) valid' new newPos).endpoint where
  node := p.node
  free := p.free
  ordinary := p.ordinary
  slot := Retention.appendSlots p.slot
  zero := by
    change Retention.appendSlots p.slot (0 : Fin (E.d+1)).castSucc = _
    rw [Retention.appendSlots_cast, p.zero]
    rfl
  base := p.base
  original := p.original
  originalFree := p.originalFree
  freeNode := p.freeNode
  dependent := p.dependent
  coefficients := p.coefficients
  unused := p.unused

/-- Each new store selects an actual tail. The comparison before the
stores already uses old indices in the selected original store, so the
new tail composes with that same clock after both stores.
Source: `04-calculus.tex:223–241,1121–1133`; `05-elimination.tex:254–269`. -/
theorem afterPairedStores_chronological {s : ℕ → ℕ} {compare : SlotComparison source}
    (prior : p.Chronological (old.storedMap.subsequence ∘ s) compare)
    (stored : let out := p.afterPairedStores f valid old oldPos valid' new newPos
      out.SameStage (s ∘ new.storedMap.subsequence) (compare _ _ out)) :
    (p.afterPairedStores f valid old oldPos valid' new newPos).Chronological
      (s ∘ new.storedMap.subsequence) compare := by
  let out := p.afterPairedStores f valid old oldPos valid' new newPos
  have inserted : p.sameInsertion out := ⟨HEq.rfl, HEq.rfl, prior.2.1, rfl⟩
  let oldInstruction := Instruction.absorb f
  let newInstruction := Instruction.absorb (p.raise f)
  refine p.chronological_append_at_hits out old.storedMap.map new.storedMap.map
    old.storedMap.strictMono new.storedMap.strictMono prior stored inserted
    oldInstruction newInstruction rfl rfl (Or.inl ⟨f, rfl, rfl⟩)
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl) ?_
  refine Eventually.of_forall fun a => ?_
  have exactHit : new.storedMap.anchors.point a = D.anchors.point (new.storedMap.subsequence a) :=
    new.storedMap.exact_hit a
  change Tendsto id (𝓝 (new.storedMap.anchors.point a)) (𝓝 (D.anchors.point (new.storedMap.subsequence a)))
  rw [← exactHit]
  exact tendsto_id

#print axioms afterPairedStores_chronological

/-- The two actual stores have a common anchored product on one
smaller ordinary ball. Their matched scalar values and history clocks
follow from the preceding retest.
Source: `04-calculus.tex:223–241,1121–1133`; `05-elimination.tex:254–269`. -/
theorem afterPairedStores_sameStage_of_slots {s : ℕ → ℕ}
    {before : Fin (E.d+1) → Prop} {compare : Fin (E.d+1+1) → Prop}
    (same : p.SameStage (old.storedMap.subsequence ∘ s) before) (arrays : ∀ j, compare j) :
    (p.afterPairedStores f valid old oldPos valid' new newPos).SameStage
      (s ∘ new.storedMap.subsequence) compare := by
  let E' := (E.chain.absorb f valid old oldPos).endpoint
  let D' := (D.chain.absorb (p.raise f) valid' new newPos).endpoint
  let R := ScheduledPreparedRetention.afterStore D.chain p valid' new newPos
  let out := p.afterPairedStores f valid old oldPos valid' new newPos
  let clock := s ∘ new.storedMap.subsequence
  have stage := ScheduledPreparedRetention.afterStore_sameStage_of_slots D.chain p valid' new newPos
    (after := fun _ => True) same (fun _ => trivial)
  have hits : ∀ᶠ a in atTop, out.project (D'.anchors.point a) = E'.anchors.point (clock a) := by
    filter_upwards [stage.anchors] with a onOld
    have oldHit : E'.anchors.point (clock a) = E.anchors.point (old.storedMap.subsequence (clock a)) :=
      old.storedMap.exact_hit (clock a)
    exact onOld.trans oldHit.symm
  have strict : StrictMono s := fun _ _ h => old.storedMap.strictMono.lt_iff_lt.mp (same.strict h)
  refine ⟨strict.comp new.storedMap.strictMono, hits, stage.clock, ?_, arrays⟩
  · obtain ⟨r, hr, room⟩ := stage.common
    let front : Space D.n →L[ℝ] Space E.n := coordinateSelector p.ordinary
    let free : Space D.k →L[ℝ] Space E.k := coordinateSelector p.free
    have frontBase : front D.b = E.b := funext p.base
    have ordinaryProjection (x : Space (D.n+D.k)) : E'.field.ordinaryInput (out.project x) =
        front (D'.field.ordinaryInput x) := by
      funext i
      change p.project x (Fin.castAdd E.k i) = x (Fin.castAdd D.k (p.ordinary i))
      exact Fin.append_left _ _ _
    have freeProjection (x : Space (D.n+D.k)) : E'.field.freeInput (out.project x) =
        free (D'.field.freeInput x) := by
      funext i
      change p.project x (Fin.natAdd E.n i) = x (Fin.natAdd D.n (p.free i))
      exact Fin.append_right _ _ _
    have ordinaryAtBase : ∀ᶠ t in 𝓝 D.b, front t ∈ E'.field.core.ordinaryDomain :=
      ((frontBase ▸ front.continuous.continuousAt.tendsto : Tendsto front (𝓝 D.b) (𝓝 E.b))).eventually
        (E'.field.core.ordinaryDomain_open.mem_nhds E'.field.core.ordinary_contains)
    obtain ⟨r', hr', frontRoom⟩ := Metric.mem_nhds_iff.mp ordinaryAtBase
    let radius := min r r'
    refine ⟨radius, lt_min hr hr', ?_⟩
    filter_upwards [room, hits] with a given hit
    obtain ⟨ε, hε, checked⟩ := given
    let v := D'.field.freeInput (D'.anchors.point a)
    have freeAtHit : free v ∈ E'.field.core.freeDomain := by
      have equal : free v = E'.field.freeInput (E'.anchors.point (clock a)) :=
        (freeProjection (D'.anchors.point a)).symm.trans (congrArg E'.field.freeInput hit)
      exact equal.symm ▸ ((E'.field.core.real_domain_product _).mp (E'.anchors.admissible (clock a))).2
    obtain ⟨ε', hε', freeRoom⟩ := Metric.mem_nhds_iff.mp
      ((free.continuous.tendsto v).eventually (E'.field.core.freeDomain_open.mem_nhds freeAtHit))
    refine ⟨min ε ε', lt_min hε hε', fun x t z => ?_⟩
    have tR := (lt_min_iff.mp t).1
    have zR := (lt_min_iff.mp z).1
    have atPoint := checked x tR zR
    have onOld : out.project x ∈ E'.field.core.realDomain := by
      apply (E'.field.core.real_domain_product _).mpr
      change E'.field.ordinaryInput (out.project x) ∈ E'.field.core.ordinaryDomain ∧
        E'.field.freeInput (out.project x) ∈ E'.field.core.freeDomain
      have ordinaryAdmitted : front (D'.field.ordinaryInput x) ∈ E'.field.core.ordinaryDomain :=
        frontRoom (mem_ball.mpr (lt_min_iff.mp t).2)
      have freeAdmitted : free (D'.field.freeInput x) ∈ E'.field.core.freeDomain :=
        freeRoom (mem_ball.mpr (lt_min_iff.mp z).2)
      exact ⟨(ordinaryProjection x).symm ▸ ordinaryAdmitted, (freeProjection x).symm ▸ freeAdmitted⟩
    refine ⟨atPoint.target, onOld, atPoint.map, ?_, ?_⟩
    · intro j
      exact (atPoint.scale j).trans (old.storedMap.current_scale _ onOld j).symm
    · intro j
      induction j using Fin.lastCases with
      | cast j =>
        change Fin (E.d+1) at j
        change (new.stored (Retention.appendSlots p.slot j.castSucc)).value x =
          (old.stored j.castSucc).value (out.project x)
        rw [Retention.appendSlots_cast]
        exact (atPoint.value j).trans (old.stored_old_value j onOld).symm
      | last =>
        change (new.stored (Retention.appendSlots p.slot (Fin.last (E.d+1)))).value x =
          (old.stored (Fin.last (E.d+1))).value (out.project x)
        rw [Retention.appendSlots_last, new.stored_result_value atPoint.target, old.stored_result_value onOld]
        have ordinaryCont : Continuous D'.field.ordinaryInput := continuous_pi fun i => continuous_apply _
        have freeCont : Continuous D'.field.freeInput := continuous_pi fun i => continuous_apply _
        have near : ∀ᶠ y in 𝓝 x, R.AtPoint y := by
          filter_upwards [(ordinaryCont.tendsto x).eventually (isOpen_ball.mem_nhds (mem_ball.mpr tR)),
            (freeCont.tendsto x).eventually (isOpen_ball.mem_nhds (mem_ball.mpr zR))] with y onOrd onFree
          exact checked y (mem_ball.mp onOrd) (mem_ball.mp onFree)
        have form := Route.ScheduledPreparedRetention.afterStore_formula_value E D p valid' new newPos f
        exact (form atPoint.target).symm.trans ((R.formula_germ near f).self_of_nhds)

/-- The two recuts preserve all earlier signed arrays. For the appended
slot the signed transport is the result of the matched calculation.
Source: `04-calculus.tex:223–241,1121–1133`. -/
theorem afterPairedStores_sameStage {s : ℕ → ℕ}
    (same : p.SameStage (old.storedMap.subsequence ∘ s))
    (arrays : p.RetainsArray (old.stored (Fin.last (E.d+1))).core.tree.array
      (new.stored (Fin.last (D.d+1))).core.tree.array) :
    (p.afterPairedStores f valid old oldPos valid' new newPos).SameStage (s ∘ new.storedMap.subsequence) := by
  refine p.afterPairedStores_sameStage_of_slots f valid old oldPos valid' new newPos same ?_
  intro j
  induction j using Fin.lastCases with
  | cast j =>
    change Fin (E.d+1) at j
    change p.RetainsArray (old.stored j.castSucc).core.tree.array
      (new.stored (Retention.appendSlots p.slot j.castSucc)).core.tree.array
    rw [Retention.appendSlots_cast, old.stored_old_tree j, new.stored_old_tree (p.slot j)]
    exact same.arrays j
  | last =>
    change p.RetainsArray (old.stored (Fin.last (E.d+1))).core.tree.array
      (new.stored (Retention.appendSlots p.slot (Fin.last (E.d+1)))).core.tree.array
    rw [Retention.appendSlots_last]
    exact arrays

#print axioms afterPairedStores_sameStage

/-- Recompute the same admissible formula on the tested chart and use
its actual store. Its signed result arrays are compared for this chosen
read, and the old slot names, real product and chronology follow.
Source: `04-calculus.tex:197–241,1121–1133`; `05-elimination.tex:254–269`. -/
theorem reach_retested_store
    {s : ℕ → ℕ} (prior : p.Chronological (old.storedMap.subsequence ∘ s))
    (formation : Route.ScheduledPreparedFormationOn source) :
    let valid' := prior.1.admissible f valid
    ∃ (new : ScheduledPreparedState.Reading D.slots D.anchors (value D.slots (p.raise f)))
      (newPos : (new.next.fields new.slot).Positive),
      p.RetainsArray (old.stored (Fin.last (E.d+1))).core.tree.array
        (new.stored (Fin.last (D.d+1))).core.tree.array →
        let out := p.afterPairedStores f valid old oldPos valid' new newPos
        p.sameInsertion out ∧ out.Chronological (s ∘ new.storedMap.subsequence) := by
  intro valid'
  obtain ⟨new, newPos⟩ := prior.1.exists_retested_positive_read formation f valid old oldPos
  refine ⟨new, newPos, fun arrays => ?_⟩
  exact ⟨⟨HEq.rfl, HEq.rfl, prior.2.1, rfl⟩,
    p.afterPairedStores_chronological f valid old oldPos valid' new newPos prior
      (p.afterPairedStores_sameStage f valid old oldPos valid' new newPos prior.1 arrays)⟩

#print axioms reach_retested_store

/-- The contexts of the two literal stores are recuts, so their
retained dependent background arrays are those of the earlier pair.
Source: `04-calculus.tex:223–241,1121–1133`. -/
theorem afterPairedStores_backgrounds (background : p.BackgroundArrays) :
    (p.afterPairedStores f valid old oldPos valid' new newPos).BackgroundArrays := by
  intro i dependent
  have oldCut : PacketRestriction (E.slots 0).core (old.stored 0).core :=
    old.stored_zero.symm ▸ old.next.context
  have newCut : PacketRestriction (D.slots 0).core (new.stored 0).core :=
    new.stored_zero.symm ▸ new.next.context
  change p.RetainsArray ((old.stored 0).core.backgroundAtlas i).tree.array
    ((new.stored 0).core.backgroundAtlas (p.node i)).tree.array
  rw [oldCut.backgroundAtlas, newCut.backgroundAtlas]
  exact background i dependent

#print axioms afterPairedStores_backgrounds

include oldPos newPos in
/-- The selected stored results have the same ordinary limiting germ
under the retained projection. Both lateral coefficients at exponent zero
are determined by that germ on the matched physical product.
Source: `04-calculus.tex:197–209,561–586,1121–1133`. -/
theorem retested_store_zero_coeff {sub : ℕ → ℕ} (same : p.SameStage sub)
    (sign : Bool) :
    ((new.stored (Fin.last (D.d+1))).core.tree.array sign).coeff 0 =
      p.coefficientPullback (((old.stored (Fin.last (E.d+1))).core.tree.array sign).coeff 0) := by
  obtain ⟨U⟩ := old.ordinary_limit oldPos
  obtain ⟨W⟩ := new.ordinary_limit newPos
  obtain ⟨rU, hrU, hU⟩ :=
    OrdinaryPacketLimit.uniform_of_restriction (A := E.anchors) U old.restriction old.value_on_result
  obtain ⟨rW, hrW, hW⟩ :=
    OrdinaryPacketLimit.uniform_of_restriction (A := D.anchors) W new.restriction new.value_on_result
  have limits := same.matched_ordinary_limits f hrU hrW hU hW
  rw [old.stored_last, new.stored_last, U.zero_coefficient sign, W.zero_coefficient sign]
  apply Subtype.ext
  change ((fun t : Space D.n => (W.value t : ℂ)) : Germ (𝓝 D.b) ℂ) =
    ((fun t : Space D.n => (U.value (t ∘ p.ordinary) : ℂ)) : Germ (𝓝 D.b) ℂ)
  exact Germ.coe_eq.mpr (limits.mono fun _ eq => congrArg Complex.ofReal eq)

#print axioms retested_store_zero_coeff

/-- The selected old slots retain their previous zero coefficients, and
the appended slot's two coefficients are the matched ordinary limits.
Source: `04-calculus.tex:197–209,561–586,1121–1133`. -/
theorem afterPairedStores_zero_coefficients {sub : ℕ → ℕ} (same : p.SameStage sub)
    (j : Fin (E.d+1+1)) (sign : Bool) :
    let out := p.afterPairedStores f valid old oldPos valid' new newPos
    ((new.stored (out.slot j)).core.tree.array sign).coeff 0 =
      out.coefficientPullback (((old.stored j).core.tree.array sign).coeff 0) := by
  dsimp only
  induction j using Fin.lastCases with
  | cast j =>
    change Fin (E.d+1) at j
    change ((new.stored (Retention.appendSlots p.slot j.castSucc)).core.tree.array sign).coeff 0 =
      p.coefficientPullback (((old.stored j.castSucc).core.tree.array sign).coeff 0)
    rw [Retention.appendSlots_cast, old.stored_old_tree j, new.stored_old_tree (p.slot j)]
    have pair := (same.arrays j).1 sign 0
    rw [show raiseExponent p.node 0 = 0 from (raiseExponentAdd p.node).map_zero] at pair
    exact pair
  | last =>
    change ((new.stored (Retention.appendSlots p.slot (Fin.last (E.d+1)))).core.tree.array sign).coeff 0 =
      p.coefficientPullback (((old.stored (Fin.last (E.d+1))).core.tree.array sign).coeff 0)
    rw [Retention.appendSlots_last]
    exact p.retested_store_zero_coeff f old oldPos new newPos same sign

#print axioms afterPairedStores_zero_coefficients

/-- The actual paired stores enter the next limiting square with
matched zero coefficients, a shared real product and the selected hit clock.
Source: `04-calculus.tex:197–220,223–241,1121–1133`. -/
theorem afterPairedStores_sameStage_zero {s : ℕ → ℕ} {before : Fin (E.d+1) → Prop}
    (same : p.SameStage (old.storedMap.subsequence ∘ s) before) :
    let out := p.afterPairedStores f valid old oldPos valid' new newPos
    out.SameStage (s ∘ new.storedMap.subsequence) out.zeroCoefficients := by
  have physical := p.afterPairedStores_sameStage_of_slots f valid old oldPos valid' new newPos
    same (compare := fun _ => True) (fun _ => trivial)
  exact ⟨physical.strict, physical.anchors, physical.clock, physical.common, physical.zero_coefficients⟩

#print axioms afterPairedStores_sameStage_zero

/-- A reached positive store can be repeated after any matched
physical stage, carrying its exact clocks and ordinary limiting germs.
Source: `04-calculus.tex:197–241,561–586,1121–1133`. -/
theorem reach_retested_store_from_common {s : ℕ → ℕ} {before : Fin (E.d + 1) → Prop}
    (prior : p.SameStage (old.storedMap.subsequence ∘ s) before) (passive : p.Passive)
    (formation : Route.ScheduledPreparedFormationOn source) :
    let valid' := prior.admissible f valid
    ∃ (new : ScheduledPreparedState.Reading D.slots D.anchors (value D.slots (p.raise f)))
      (newPos : (new.next.fields new.slot).Positive),
      let out := p.afterPairedStores f valid old oldPos valid' new newPos
      p.sameInsertion out ∧ out.SameStage (s ∘ new.storedMap.subsequence) out.zeroCoefficients := by
  intro valid'
  obtain ⟨new, newPos⟩ := prior.exists_retested_positive_read formation f valid old oldPos
  exact ⟨new, newPos, ⟨HEq.rfl, HEq.rfl, passive, rfl⟩,
    p.afterPairedStores_sameStage_zero f valid old oldPos valid' new newPos prior⟩

#print axioms reach_retested_store_from_common

/-- Appending the actual store preserves the matched ordinary limits
at every earlier recipe position and at the new positive slot.
Source: `04-calculus.tex:197–209,223–241,1121–1133`. -/
theorem reach_retested_store_chronological_zero {s : ℕ → ℕ}
    (prior : p.Chronological (old.storedMap.subsequence ∘ s) (fun _ _ g => g.zeroCoefficients))
    (formation : Route.ScheduledPreparedFormationOn source) :
    let valid' := prior.1.admissible f valid
    ∃ (new : ScheduledPreparedState.Reading D.slots D.anchors (value D.slots (p.raise f)))
      (newPos : (new.next.fields new.slot).Positive),
      let out := p.afterPairedStores f valid old oldPos valid' new newPos
      p.sameInsertion out ∧ out.Chronological (s ∘ new.storedMap.subsequence) (fun _ _ g => g.zeroCoefficients) := by
  intro valid'
  obtain ⟨new, pos', insertion, stage⟩ :=
    p.reach_retested_store_from_common f valid old oldPos prior.1 prior.2.1 formation
  exact ⟨new, pos', insertion, p.afterPairedStores_chronological f valid old oldPos valid' new pos' prior stage⟩

#print axioms reach_retested_store_chronological_zero

end Hilbert16.CleanRoom.ScheduledPreparedRetention
