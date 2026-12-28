import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchoredMap
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The common signed arrays after storing a retested formula -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}

namespace Retention

variable {E D : Endpoint source} (p : Retention E D)

/-- Equality of the actual signed Hahn series gives the slot's two germ comparisons,
including the vanishing at every nonretained exponent.
Source: `04-calculus.tex:1121–1133`. -/
theorem arrays_of_reindexSeries {i : Fin (E.d + 1)}
    (h : ∀ sign, ((D.slots (p.slot i)).core.tree.array sign).toHahnSeries =
      p.reindexSeries ((E.slots i).core.tree.array sign).toHahnSeries) : p.arrays i := by
  constructor
  · intro sign ν
    let μ := exponentOfCoordinates E.m ν
    have eq := congrArg (fun y => y.coeff (raiseExponent p.node μ)) (h sign)
    rw [p.reindexSeries_retained] at eq
    have germ := congrArg Subtype.val eq
    rw [p.coefficientPullback_val] at germ
    simpa only [Retest.CoefficientArray.toHahnSeries, raiseExponent, μ, exponentCoordinates_ofCoordinates] using germ
  · intro sign ν j inserted ne
    let μ := exponentOfCoordinates D.m ν
    have outside : μ ∉ range (raiseExponent p.node) := by
      rintro ⟨ξ, eq⟩
      have atIndex := congrArg (fun α => exponentCoordinates D.m α j) eq
      simp only [raiseExponent, μ, exponentCoordinates_ofCoordinates, extendScaleCoefficient_new _ _ _ inserted] at atIndex
      exact ne atIndex.symm
    have eq := congrArg (fun y => y.coeff μ) (h sign)
    rw [p.reindexSeries_new _ outside] at eq
    exact eq

variable {sub : ℕ → ℕ} (same : p.SameStage sub)
  (f : PacketFormula (E.d + 1) E.n E.m E.k)
  (admitted : Stage.wellFormed E.slots E.anchors f)
  (old : (E.history.packet f).isSome) (pos : ((E.history.packet f).get old).Positive)
  (store : Stage.canStore E.slots E.anchors f old)
  (new : (D.history.packet (p.raise f)).isSome)

private def oldStored : Endpoint source := (E.history.absorb f admitted old pos store).endpoint

private def newStored : Endpoint source :=
  let built := same.retested_positive f old pos new
  (D.history.absorb (p.raise f) (same.admissible f admitted) new built.1 built.2.1).endpoint

private def storeBoth :
    Retention (oldStored f admitted old pos store) (newStored p same f admitted old pos new) where
  node := p.node
  free := p.free
  ordinary := p.ordinary
  slot := appendSlots p.slot
  zero := p.appendSlots_zero
  base := p.base
  original := p.original
  oldFree := p.oldFree
  freeNode := p.freeNode
  dependent := p.dependent
  coefficients := p.coefficients
  unused := p.unused

private theorem storeBoth_slot_cast (i : Fin (E.d + 1)) :
    (p.storeBoth same f admitted old pos store new).slot i.castSucc = (p.slot i).castSucc := by
  exact appendSlots_cast p.slot i

private theorem storeBoth_slot_last :
    (p.storeBoth same f admitted old pos store new).slot (Fin.last (E.d + 1)) = Fin.last (D.d + 1) := by
  exact appendSlots_last p.slot

private def oldOnset : ℕ := (Stage.store_tail E.slots E.anchors f old E.history.ready store).choose

private def newOnset : ℕ :=
  (Stage.store_tail D.slots D.anchors (p.raise f) new D.history.ready
    (same.retested_positive f old pos new).2.1).choose

/-- Storing the successful retest preserves the arrays of every previous slot, and
the signed array identity of the computed formula is used at the appended slot.
Source: `04-calculus.tex:223–241,1121–1133`, `05-elimination.tex:254–269`. -/
theorem storeBoth_arrays
    (formula : ∀ sign, (((D.history.packet (p.raise f)).get new).core.tree.array sign).toHahnSeries =
      p.reindexSeries (((E.history.packet f).get old).core.tree.array sign).toHahnSeries) :
    ∀ i, (p.storeBoth same f admitted old pos store new).arrays i := by
  intro i
  change Fin (E.d + 1 + 1) at i
  let out := p.storeBoth same f admitted old pos store new
  apply out.arrays_of_reindexSeries
  intro sign
  change (((newStored p same f admitted old pos new).slots (out.slot i)).core.tree.array sign).toHahnSeries =
    p.reindexSeries (((oldStored f admitted old pos store).slots i).core.tree.array sign).toHahnSeries
  induction i using Fin.lastCases with
  | last =>
    have slot := p.storeBoth_slot_last same f admitted old pos store new
    rw [show out.slot (Fin.last (E.d + 1)) = Fin.last (D.d + 1) from slot]
    change (((Stage.stored D.slots D.anchors (p.raise f) new (Fin.last (D.d + 1))).core.tree.array sign).toHahnSeries) =
      p.reindexSeries (((Stage.stored E.slots E.anchors f old (Fin.last (E.d + 1))).core.tree.array sign).toHahnSeries)
    simpa only [Stage.stored, Fin.snoc_last, StageHistory.packet] using formula sign
  | cast j =>
    have slot := p.storeBoth_slot_cast same f admitted old pos store new j
    rw [show out.slot j.castSucc = (p.slot j).castSucc from slot]
    change (((Stage.stored D.slots D.anchors (p.raise f) new (p.slot j).castSucc).core.tree.array sign).toHahnSeries) =
      p.reindexSeries (((Stage.stored E.slots E.anchors f old j.castSucc).core.tree.array sign).toHahnSeries)
    simpa only [Stage.stored, Fin.snoc_castSucc] using arrays.reindexSeries p (same.2.2.2.2 j) sign

/-- A successful pair of stored calculations keeps the real comparison on a common
ordinary ball and on the actual matched free neighborhoods. The anchor indices read both
store restrictions. Source: `04-calculus.tex:223–241,1121–1133`,
`05-elimination.tex:254–269`. -/
theorem storeBoth_sameStage
    (formula : ∀ sign, (((D.history.packet (p.raise f)).get new).core.tree.array sign).toHahnSeries =
      p.reindexSeries (((E.history.packet f).get old).core.tree.array sign).toHahnSeries)
    {tail : ℕ → ℕ} (strict : StrictMono tail)
    (clock : ∀ᶠ a in atTop, sub (a + p.newOnset same f old pos new) = tail a + oldOnset f old store) :
    (p.storeBoth same f admitted old pos store new).SameStage tail := by
  let X := oldStored f admitted old pos store
  let Y := newStored p same f admitted old pos new
  let out := p.storeBoth same f admitted old pos store new
  let s : ℕ → ℕ := fun a => a + oldOnset f old store
  let u : ℕ → ℕ := fun a => a + p.newOnset same f old pos new
  have late : Tendsto u atTop atTop :=
    (show StrictMono u from fun _ _ h => Nat.add_lt_add_right h _).tendsto_atTop
  have oldPoint (a : ℕ) : X.anchors.point a = E.anchors.point (s a) := rfl
  have newPoint (a : ℕ) : Y.anchors.point a = D.anchors.point (u a) := rfl
  have hit : ∀ᶠ a in atTop, out.project (Y.anchors.point a) = X.anchors.point (tail a) := by
    filter_upwards [late.eventually same.2.1, clock] with a ha align
    change sub (u a) = s (tail a) at align
    rw [newPoint, oldPoint, ← align]
    exact ha
  have index : ∀ᶠ a in atTop, Y.index a = X.index (tail a) := by
    filter_upwards [late.eventually same.2.2.1, clock] with a ha align
    change sub (u a) = s (tail a) at align
    change D.index (u a) = E.index (s (tail a))
    rw [← align]
    exact ha
  refine ⟨strict, hit, index, ?_, p.storeBoth_arrays same f admitted old pos store new formula⟩
  let ordinary : Space D.n →L[ℝ] Space E.n := coordinateSelector p.ordinary
  let free : Space D.k →L[ℝ] Space E.k := coordinateSelector p.free
  let U := Y.field.core.ordinaryDomain ∩ ordinary ⁻¹' X.field.core.ordinaryDomain
  let W := Y.field.core.freeDomain ∩ free ⁻¹' X.field.core.freeDomain
  have openU : IsOpen U := Y.field.core.ordinaryDomain_open.inter
    (X.field.core.ordinaryDomain_open.preimage ordinary.continuous)
  have openW : IsOpen W := Y.field.core.freeDomain_open.inter
    (X.field.core.freeDomain_open.preimage free.continuous)
  have base : D.b ∈ U := ⟨Y.field.core.ordinary_contains, by
    change ordinary D.b ∈ X.field.core.ordinaryDomain
    rw [show ordinary D.b = E.b from funext p.base]
    exact X.field.core.ordinary_contains⟩
  have ordinary_proj (x : Space (D.n + D.k)) : E.field.ordinaryInput (p.project x) = ordinary (D.field.ordinaryInput x) := by
    funext j
    change p.project x (Fin.castAdd E.k j) = x (Fin.castAdd D.k (p.ordinary j))
    rw [project, Fin.append_left]
  have free_proj (x : Space (D.n + D.k)) : E.field.freeInput (p.project x) = free (D.field.freeInput x) := by
    funext j
    change p.project x (Fin.natAdd E.n j) = x (Fin.natAdd D.n (p.free j))
    rw [project, Fin.append_right]
  obtain ⟨ρ, positive, smallOrdinary⟩ := Metric.isOpen_iff.mp openU _ base
  obtain ⟨r, hr, room⟩ := same.2.2.2.1
  refine ⟨min r ρ, lt_min hr positive, ?_⟩
  filter_upwards [hit, late.eventually room] with a matchAnchor localRoom
  obtain ⟨ε, hε, checked⟩ := localRoom
  let point := D.field.freeInput (Y.anchors.point a)
  have inFree : point ∈ W := by
    refine ⟨((Y.field.core.real_domain_product _).mp (Y.anchors.admissible a)).2, ?_⟩
    have hitFree : free point = E.field.freeInput (X.anchors.point (tail a)) :=
      (free_proj (Y.anchors.point a)).symm.trans (congrArg E.field.freeInput matchAnchor)
    change free point ∈ X.field.core.freeDomain
    rw [hitFree]
    exact ((X.field.core.real_domain_product _).mp (X.anchors.admissible (tail a))).2
  obtain ⟨δ, hδ, smallFree⟩ := Metric.isOpen_iff.mp openW _ inFree
  refine ⟨min ε δ, lt_min hε hδ, ?_⟩
  intro x ordinaryNear freeNear
  have inU : D.field.ordinaryInput x ∈ U := smallOrdinary (mem_ball.mpr (lt_min_iff.mp ordinaryNear).2)
  have inW : D.field.freeInput x ∈ W := smallFree (mem_ball.mpr (lt_min_iff.mp freeNear).2)
  have hxY : x ∈ Y.field.core.realDomain := (Y.field.core.real_domain_product _).mpr ⟨inU.1, inW.1⟩
  have ordinaryX : ordinary (D.field.ordinaryInput x) ∈ X.field.core.ordinaryDomain := inU.2
  have freeX : free (D.field.freeInput x) ∈ X.field.core.freeDomain := inW.2
  have hxX : p.project x ∈ X.field.core.realDomain := by
    apply (X.field.core.real_domain_product _).mpr
    constructor
    · exact (congrArg (fun y => y ∈ X.field.core.ordinaryDomain) (ordinary_proj x)).mpr ordinaryX
    · exact (congrArg (fun y => y ∈ X.field.core.freeDomain) (free_proj x)).mpr freeX
  have originalFree : dist (D.field.freeInput x) (D.field.freeInput (D.anchors.point (u a))) < ε := by
    rw [← newPoint]
    exact (lt_min_iff.mp freeNear).1
  obtain ⟨_, _, input, scales, values⟩ := checked x (lt_min_iff.mp ordinaryNear).1 originalFree
  have newCan := (same.retested_positive f old pos new).2.1
  have scaleX := scale_on_cut (Stage.store_restriction E.slots E.anchors f old E.history.ready store) hxX
  have scaleY := scale_on_cut (Stage.store_restriction D.slots D.anchors (p.raise f) new D.history.ready newCan) hxY
  refine ⟨hxY, hxX, input, fun j => (congrFun scaleY _).trans ((scales j).trans (congrFun scaleX _).symm), ?_⟩
  intro i
  change Fin (E.d + 1 + 1) at i
  induction i using Fin.lastCases with
  | last =>
    have last := p.storeBoth_slot_last same f admitted old pos store new
    change (Y.slots (out.slot (Fin.last (E.d + 1)))).value x = (X.slots (Fin.last (E.d + 1))).value (p.project x)
    rw [show out.slot (Fin.last (E.d + 1)) = Fin.last (D.d + 1) from last]
    change (Stage.stored D.slots D.anchors (p.raise f) new (Fin.last (D.d + 1))).value x =
      (Stage.stored E.slots E.anchors f old (Fin.last (E.d + 1))).value (p.project x)
    simp only [Stage.stored, Fin.snoc_last]
    have newMem := (Stage.store_domain D.slots D.anchors (p.raise f) new newCan 0).subset hxY
    have oldMem := (Stage.store_domain E.slots E.anchors f old store 0).subset hxX
    have newValue := (D.history.packet_result (p.raise f) (Option.some_get new).symm).2.2.1 newMem
    have oldValue := (E.history.packet_result f (Option.some_get old).symm).2.2.1 oldMem
    simp only [StageHistory.packet, StageHistory.value] at newValue oldValue
    rw [newValue, oldValue]
    let neighborhood := productSet (ball D.b r) (ball (D.field.freeInput (D.anchors.point (u a))) ε)
    have near : neighborhood ∈ 𝓝 x := (productSet_open _ _ isOpen_ball isOpen_ball).mem_nhds
      ⟨mem_ball.mpr (lt_min_iff.mp ordinaryNear).1, mem_ball.mpr originalFree⟩
    have valuesNear : ∀ᶠ y in 𝓝 x, p.matchesAt y := Filter.eventually_of_mem near fun y hy => by
      have comparison := checked y hy.1 hy.2
      exact comparison.2.2.2
    exact (p.formula_germ valuesNear f).self_of_nhds
  | cast j =>
    have slot := p.storeBoth_slot_cast same f admitted old pos store new j
    change (Y.slots (out.slot j.castSucc)).value x = (X.slots j.castSucc).value (p.project x)
    rw [show out.slot j.castSucc = (p.slot j).castSucc from slot]
    change (Stage.stored D.slots D.anchors (p.raise f) new (p.slot j).castSucc).value x =
      (Stage.stored E.slots E.anchors f old j.castSucc).value (p.project x)
    simpa only [Stage.stored, Fin.snoc_castSucc] using values j

/-- Append the actual stored formula to the two matched recipes. The relative anchor
clock uses the two literal store tails, and the compared input maps are unchanged.
Source: `04-calculus.tex:223–241,1121–1133`, `05-elimination.tex:254–269`. -/
theorem storeBoth_chronological (chronology : p.chronological sub)
    (formula : ∀ sign, (((D.history.packet (p.raise f)).get new).core.tree.array sign).toHahnSeries =
      p.reindexSeries (((E.history.packet f).get old).core.tree.array sign).toHahnSeries)
    {tail : ℕ → ℕ} (strict : StrictMono tail)
    (clock : ∀ᶠ a in atTop, sub (a + p.newOnset chronology.1 f old pos new) = tail a + oldOnset f old store) :
    (p.storeBoth chronology.1 f admitted old pos store new).chronological tail := by
  refine ⟨p.storeBoth_sameStage chronology.1 f admitted old pos store new formula strict clock, chronology.2.1, ?_⟩
  let e : ℕ → ℕ := fun a => a + oldOnset f old store
  let d : ℕ → ℕ := fun a => a + p.newOnset chronology.1 f old pos new
  have late : Tendsto d atTop atTop :=
    (show StrictMono d from fun _ _ h => Nat.add_lt_add_right h _).tendsto_atTop
  let oldStep := fun x : Position source (E.n + E.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ e⟩ : Position source (E.n + E.k))
  let newStep := fun x : Position source (D.n + D.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ d⟩ : Position source (D.n + D.k))
  obtain ⟨skip, bound, selected, matched⟩ := chronology.2.2
  refine ⟨skip, bound, fun hs => Position.append_preserves_leading_selection (selected hs), ?_⟩
  change List.Forall₂ _ (E.path.map oldStep ++ [⟨E, .absorb f, id, e⟩])
    ((Position.append D D.path (.absorb (p.raise f)) id d).drop skip)
  rw [Position.drop_leading_selection_append bound selected]
  apply List.rel_append
  · refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (matched.imp ?_))
    intro I J h
    obtain ⟨g, seq, stage, insert, step, indices, maps⟩ := h
    refine ⟨g, seq, stage, insert, step, ?_, ?_⟩
    · filter_upwards [late.eventually indices, clock] with a align sameClock
      change sub (d a) = e (tail a) at sameClock
      change seq (J.index (d a)) = I.index (e (tail a))
      rw [← sameClock]
      exact align
    · exact late.eventually maps
  · apply List.Forall₂.cons _ (List.Forall₂.nil)
    exact ⟨p, sub, chronology.1, ⟨HEq.rfl, HEq.rfl, chronology.2.1, rfl⟩, Or.inl ⟨f, rfl, rfl⟩,
      clock, Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl⟩

/-- The retained clock for a newly stored slot follows from the one already chosen on
the final old cohort. Injectivity of the old source clock identifies the store indices.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:43–58,254–269`. -/
theorem storeBoth_of_source_clock (chronology : p.chronological sub)
    (formula : ∀ sign, (((D.history.packet (p.raise f)).get new).core.tree.array sign).toHahnSeries =
      p.reindexSeries (((E.history.packet f).get old).core.tree.array sign).toHahnSeries)
    {tail : ℕ → ℕ} (strict : StrictMono tail)
    (sourceClock : ∀ᶠ a in atTop, D.index a = (oldStored f admitted old pos store).index (tail a)) :
    (p.storeBoth chronology.1 f admitted old pos store new).chronological
      (fun a => tail (a + p.newOnset chronology.1 f old pos new)) := by
  let onset (a : ℕ) := a + p.newOnset chronology.1 f old pos new
  have strictOnset : StrictMono onset := fun _ _ lt => Nat.add_lt_add_right lt _
  have aligned : ∀ᶠ a in atTop, sub a = tail a + oldOnset f old store := by
    filter_upwards [chronology.1.2.2.1, sourceClock] with a stage oldStage
    exact E.history.strict.injective (stage.symm.trans oldStage)
  exact p.storeBoth_chronological f admitted old pos store new chronology formula
    (strict.comp strictOnset) (strictOnset.tendsto_atTop.eventually aligned)

#print axioms arrays_of_reindexSeries
#print axioms storeBoth_arrays
#print axioms storeBoth_sameStage
#print axioms storeBoth_chronological
#print axioms storeBoth_of_source_clock

end Retention

end Hilbert16.CleanRoom
